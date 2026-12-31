import Paper6.MarkActualFields

/-! # From the partial row to a nonempty marked stage (§§6.3 and 7.1)

The same prescription is used on fixed edges and on arrows, with zero
at every slot having both ends outside the protected set. Each completed
row can be chosen independently. -/

noncomputable section
namespace Paper6.Board
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F}
  {J : ℕ → Shape Γ} {w : ℕ → P.space} {E : ℕ → Set B}
  {S : Finset Γ} {D : Proper S} {H : MarkSetup D P.readings}
  {t : ℕ → Test Γ B} {n k i j : ℕ} {M : ℕ → Set Γ}

namespace EdgeValues
variable {b : B} {x : Γ} {s : F.slot k} {g : Γ}

/-- The incident slots of an admissible translate are exactly the translates
of the corresponding witness slots, including the formal loops. -/
theorem Valid.asks_iff (d : Valid H J E w t b M) (h : Transport H)
    (ki : k ≤ i) (hg : g ∈ M i) :
    asks J w M k x s i g ↔ x ∈ hole J g i ∨ P.endAt b k x s ∈ hole J g i := by
  refine ⟨d.transfer_slot h,fun ha => ⟨ki,hg,?_⟩⟩
  have mem {u : Γ} (hu : u ∈ hole J g i) : g⁻¹*u ∈ (J i).B := by
    obtain ⟨v,hv,rfl⟩ := (mem_hole J _ _ _).mp hu
    simpa
  rcases ha with e|e
  · exact .inl (mem e)
  have hc := ((d.hist i ⟨g,hg⟩).entry i (Nat.lt_succ_self _)).subset (d.adm i hg)
  have near : D.d (g⁻¹ * P.endAt b k x s) (g⁻¹ * x) ≤ 1 := by
    rw [D.left,D.symm]
    exact h.short _ _ _ _
  refine .inr ?_
  rw [← h.local_eq (w i).val.1.1 _ _ hc.1 _ (mem e) _ near,h.move]
  exact mem e

/-- A row agrees at every edge meeting each protected hole, and vanishes
outside those edges. The equalities in the first field are evaluated in
the graph for the current base point. -/
structure Partial (P : Rules Γ B F) (J : ℕ → Shape Γ) (w : ℕ → P.space)
    (b : B) (M : ℕ → Set Γ) (k : ℕ) (f : Track Γ (Ltr F k)) : Prop where
  hit : ∀ i, k ≤ i → ∀ g ∈ M i, ∀ x s,
    x ∈ hole J g i ∨ P.endAt b k x s ∈ hole J g i →
    f x s = (w i).val.2.2 k (g⁻¹*x) s
  off : ∀ x s, x ∉ ⋃ n, protectedAt J M k n →
    P.endAt b k x s ∉ ⋃ n, protectedAt J M k n → f x s = blank F k

/-- The simultaneous partial row is well defined for every legal marking. -/
theorem Valid.partial_row (d : Valid H J E w t b M) (h : Transport H) (k : ℕ) :
    Partial P J w b M k (initial J w M k) :=
  ⟨fun _ ki _ hg _ _ ha => d.prescribed h ((d.asks_iff h ki hg).mpr ha),
    fun _ _ => d.off h⟩

/-- On finite markings the unrestricted union agrees with the finite
protected set when unused marks are empty. -/
theorem finite_union (empty : ∀ i, n ≤ i → M i = ∅) :
    (⋃ m, protectedAt J M k m) = protectedAt J M k n := by
  refine Subset.antisymm (iUnion_subset fun m => ?_) (subset_iUnion _ n)
  rintro v ⟨i,ki,_,g,hg,hv⟩
  have hi : i < n := lt_of_not_ge fun le => (Set.nonempty_of_mem hg).ne_empty (empty i le)
  exact ⟨i,ki,hi,g,hg,hv⟩

/-- Each filling is required to preserve only the incident slots.
Rows are indexed from zero. -/
def Fills (P : Rules Γ B F) (J : ℕ → Shape Γ) (b : B) (M : ℕ → Set Γ)
    (k : ℕ) (f a : Track Γ (Ltr F k)) : Prop :=
  P.legal b k a ∧ ∀ x s, x ∈ ⋃ n, protectedAt J M k n ∨
    P.endAt b k x s ∈ ⋃ n, protectedAt J M k n → a x s = f x s

/-- Reduce the finite induction to filling the explicitly constructed
partial rows. The label at each unprotected site is the zero sequence. -/
theorem completes (h : Transport H)
    (fill : ∀ J E w t n, H.History J E w t n → ∀ (b : B) (M : ℕ → Set Γ),
      (∀ i < n, M i ⊆ sites Γ E b i) → Nested J M n → Separated D J M n →
      Covers D J M (sites Γ E b) n → (∀ i, n ≤ i → M i = ∅) →
      ∀ k (f : Track Γ (Ltr F k)), Partial P J w b M k f → ∃ a, Fills P J b M k f a) :
    H.Completes := by
  intro J E w t n hist b M adm hn hs hc empty
  have d := valid_finite hist adm hs empty
  choose a legal using fun k =>
    fill J E w t n hist b M adm hn hs hc empty k _ (d.partial_row h k)
  let lab : P.space → ℕ → Γ → Bits := fun y k v => y.val.2.1 k v
  let L := fun i => lab (w i)
  let zero : Bits := fun _ => false
  let c : Board.Labels Γ := fun k v =>
    Paper6.Labels.read zero (Paper6.Labels.values J M L n k v)
  have hp : Paper6.Labels.Consistent J L n := by
    apply hist.labels lab
    · intro g y k v
      change y.val.2.1 k (g⁻¹⁻¹*v) = _
      rw [inv_inv]
    intro i A x y hy
    rw [h.copy] at hy
    exact hy.1
  let m : Marks Γ := fun i v => decide (v ∈ M i)
  have hm : marks m = M := by ext i v; simp [marks,m]
  let y : P.space := ⟨((b,m),c,a),fun k => (legal k).1⟩
  refine ⟨y,rfl,hm,fun i hi g hg => ?_⟩
  rw [h.copy]
  constructor
  · intro k hk v hv
    change c k (g⁻¹⁻¹*v) = _
    rw [inv_inv]
    exact Paper6.Labels.prescribed zero hist.data.geo hs hp hk hi hg hv
  intro k hk v s touch
  change a k (g⁻¹⁻¹*v) s = _
  rw [inv_inv]
  refine ((legal k).2 _ _ ?_).trans (d.copy h hk hg v s touch)
  have e := d.transfer_slot h (x := g*v) (s := s) (g := g) (i := i)
    ⟨hk,hg,by rwa [inv_mul_cancel_left]⟩
  exact e.imp (fun hv => mem_iUnion.mpr ⟨n,i,hk,hi,g,hg,hv⟩)
    (fun hv => mem_iUnion.mpr ⟨n,i,hk,hi,g,hg,hv⟩)

end EdgeValues
end Paper6.Board
