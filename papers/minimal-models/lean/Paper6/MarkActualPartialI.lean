import Paper6.BoardInput
import Paper6.InsertActualWitness
import Paper6.InsertActualPartial

/-! # The partial Case I flow over an arbitrary marking, §7.1

For each traversal read the recorded forward slot with its direction
sign. A protected vertex sees exactly the translated witness divergence.
The same construction works for the chosen marks and for the limit. -/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board Paper5.Reduction Paper5.Reduction.Shapes Board.EdgeValues

variable {Γ B X : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  (D : Proper (S ∪ A.T.image Inv.inv)) [ContinuousConstSMul Γ B] (C : ℕ → ℕ)
  {k h : ℕ} {big : 6 < m-ℓ}
  {room : ((S.card + m + ℓ : ℕ) : ℝ) - ((m-ℓ : ℕ) : ℝ) + 2 ≤ 2*h}

local notation "G" => A.network S hs H inc stay
local notation "R" => A.rulesI hs H inc stay C
local notation "U" => A.setupI hs H inc stay D C big room

theorem transportI (big : 6 < m-ℓ)
    (room : ((S.card + m + ℓ : ℕ) : ℝ) - ((m-ℓ : ℕ) : ℝ) + 2 ≤ 2*h) :
    Transport (A.setupI hs H inc stay D C big room) where
  copy := rfl
  short b _ v r := by
    rcases r with r|r
    · exact A.length_le hs H inc stay D b (slotEdge v (.inl r))
    exact A.length_le hs H inc stay D b (slotEdge v (.inr r))
  move := A.endpoint_move hs H inc stay C
  local_eq b F c hc x hx v near k r := by
    rcases r with r|r
    · rfl
    exact A.incident_arrow D b F hc hx near r

variable {J : ℕ → Shape Γ} {E : ℕ → Set B}
  {w : ℕ → (A.rulesI hs H inc stay C).space} {t : ℕ → Test Γ B}
  {M : ℕ → Set Γ} {b : B}

theorem partialI_hit {f : Field S m C k}
    (pf : EdgeValues.Partial (R) J w b M k f)
    (i : ℕ) (ki : k ≤ i) (g : Γ) (hg : g ∈ M i)
    (e : Traversal Γ S m) (he : (G b).Touch J g i e) :
    readI f e = A.copyI hs H inc stay C w k i g e := by
  rcases e with ⟨v,s⟩|⟨v,r,_|_⟩
  · exact congrArg Subtype.val (pf.hit _ ki _ hg v (.inl s) he)
  · exact congrArg Neg.neg (congrArg Subtype.val (pf.hit _ ki _ hg v (.inr r) he.symm))
  exact congrArg Subtype.val (pf.hit _ ki _ hg v (.inr r) he)

theorem partialI_off {f : Field S m C k}
    (pf : EdgeValues.Partial (R) J w b M k f)
    (e : Traversal Γ S m)
    (src : (G b).src e ∉ ⋃ n, protectedAt J M k n)
    (dst : (G b).dst e ∉ ⋃ n, protectedAt J M k n) :
    readI f e = 0 := by
  rcases e with ⟨v,s⟩|⟨v,r,_|_⟩
  · exact congrArg Subtype.val (pf.off v (.inl s) src dst)
  · exact neg_eq_zero.mpr (congrArg Subtype.val (pf.off v (.inr r) dst src))
  exact congrArg Subtype.val (pf.off v (.inr r) src dst)

/-- The bounded traversal values are antisymmetric, even on pairs of
fixed slots whose stored origins are different. Formal loops are zero. -/
theorem partialI_valid (d : Valid (U) J E w t b M) {f : Field S m C k}
    (pf : EdgeValues.Partial (R) J w b M k f) :
    (G b).valid (C k) (readI f) ∧ ∀ e, (G b).src e = (G b).dst e → readI f e = 0 := by
  have each (e : Traversal Γ S m) :
      (|readI f e| ≤ (C k : ℤ) ∧ readI f ((G b).rev e) = -readI f e) ∧
        ((G b).src e = (G b).dst e → readI f e = 0) := by
    by_cases hit : ∃ i, k ≤ i ∧ ∃ g ∈ M i, (G b).Touch J g i e
    · obtain ⟨i,ki,g,hg,he⟩ := hit
      have hc : g⁻¹ • b ∈ A.incidence D (w i).val.1.1 (J i).B :=
        (((d.hist i ⟨g,hg⟩).entry i (Nat.lt_succ_self _)).subset (d.adm i hg)).1
      rw [A.partialI_hit hs H inc stay C pf i ki g hg e he,
        A.partialI_hit hs H inc stay C pf i ki g hg _ (((G b).touch_rev _ _ _).mpr he)]
      exact ⟨A.witness_valid hs H inc stay C b w k i g e,
        fun heq => A.witness_loop hs H inc stay D C (ws := w) hc e he heq k⟩
    have src : (G b).src e ∉ ⋃ n, protectedAt J M k n := by
      intro hz
      obtain ⟨_,i,ki,_,g,hg,hv⟩ := Set.mem_iUnion.mp hz
      exact hit ⟨i,ki,g,hg,.inl hv⟩
    have dst : (G b).dst e ∉ ⋃ n, protectedAt J M k n := by
      intro hz
      obtain ⟨_,i,ki,_,g,hg,hv⟩ := Set.mem_iUnion.mp hz
      exact hit ⟨i,ki,g,hg,.inr hv⟩
    rw [A.partialI_off hs H inc stay C pf e src dst,
      A.partialI_off hs H inc stay C pf _ dst (by rw [(G b).reverse]; exact src)]
    simp
  exact ⟨fun e => (each e).1,fun e => (each e).2⟩

/-- At a protected point every traversal in the sum has the value
of a single witness. -/
theorem partialI_inside (d : Valid (U) J E w t b M) {f : Field S m C k}
    (pf : EdgeValues.Partial (R) J w b M k f)
    (v : Γ) (hv : v ∈ ⋃ n, protectedAt J M k n) :
    (G b).divergence (readI f) v = (k:ℤ)+1 := by
  obtain ⟨_,i,ki,_,g,hg,he⟩ := Set.mem_iUnion.mp hv
  have hc : g⁻¹ • b ∈ A.incidence D (w i).val.1.1 (J i).B :=
    (((d.hist i ⟨g,hg⟩).entry i (Nat.lt_succ_self _)).subset (d.adm i hg)).1
  rw [← A.witness_div hs H inc stay D C (ws := w) hc he k]
  exact sum_congr rfl fun e h =>
    A.partialI_hit hs H inc stay C pf i ki g hg e (.inl (by rwa [((G _).mem _ _).mp h]))

variable [TopologicalSpace X] [MulAction Γ X] (u : Input
  (A.setupI hs H inc stay D C big room) J E w t X)

/-- The prescriptions from the marking history supply all inputs to
the Case I completion, including the count of edges entering protection. -/
theorem partialI (k : ℕ) :
    A.PartialI hs H inc stay u.base (u.region k) C k h
      (fun x => readI (u.pre k x)) := by
  have pf (x : X) := (u.valid x).partial_row (A.transportI hs H inc stay D C big room) k
  constructor
  · intro x hx
    have h1 : (1:Γ) ∉ {v : Γ | v⁻¹ • x ∈ u.region k} := by simpa
    have z := u.count (A.counts_move hs H inc stay D) k x 1 h1
    change (A.netCounts hs H inc stay D (u.base x)).into _ _ ≤ h at z
    rw [netCounts,Network.into_counts _ _ _ _ h1] at z
    exact z
  · exact fun x => (A.partialI_valid hs H inc stay D C (u.valid x) (pf x)).1
  · exact fun x => (A.partialI_valid hs H inc stay D C (u.valid x) (pf x)).2
  · exact fun x hx => A.partialI_inside hs H inc stay D C (u.valid x) (pf x) 1 hx
  · intro x hx e he hout
    apply A.partialI_off hs H inc stay C (pf x) e
    · rw [((G _).mem _ _).mp he]
      exact hx
    exact fun v => hout ((u.sites k x _).mpr v)
  · intro x g e
    rw [Input.pre,shifted J w k g (u.shift g x),read_shift,move_mul,inv_mul_cancel,move_one]
    rfl

/-- Borel data for the canonical filling over an arbitrary marked input. -/
theorem partialI_measurable [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    Measurable (fun x => readI (u.pre k x)) := by
  refine Measurable.of_eval ?_
  have m (v) (r : S ⊕ Fin m) : Measurable (fun x => (u.pre k x v r).val) :=
    measurable_subtypeVal.comp (u.pre_meas (A.transportI hs H inc stay D C big room) k v r)
  rintro (⟨v,s⟩|⟨v,r,_|_⟩)
  · exact m v (.inl s)
  · exact (m v (.inr r)).neg
  exact m v (.inr r)

end Paper6.Flow.Graph
