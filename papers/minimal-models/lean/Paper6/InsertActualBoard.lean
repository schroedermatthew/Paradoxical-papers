import Paper6.InsertActualGraph
import Paper6.Board

/-! # §§4.3 and 9.3. Coordinates of the Case I row

There is a slot for each fixed step and each outgoing arrow. Reading a
backwards traversal negates its forward coordinate. The equations for
these readings form a closed invariant set, and recording a repaired
flow in the bounded slots loses none of its values.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Filter Topology Board

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H) (C : ℕ → ℕ)

def formatI (S : Finset Γ) (m : ℕ) (C : ℕ → ℕ) : Format where
  slot _ := S ⊕ Fin m
  finite _ := inferInstanceAs (Fintype (S ⊕ Fin m))
  C := C

abbrev Field (S : Finset Γ) (m : ℕ) (C : ℕ → ℕ) (k : ℕ) :=
  Track Γ (Ltr (formatI S m C) k)

variable {C} {k : ℕ}

def readI (f : Field S m C k) : Traversal Γ S m → ℤ
  | .inl (v,s) => (f v (.inl s)).val
  | .inr (v,i,true) => (f v (.inr i)).val
  | .inr (v,i,false) => -(f v (.inr i)).val

def slotEdge (v : Γ) : S ⊕ Fin m → Traversal Γ S m
  | .inl s => .inl (v,s)
  | .inr i => .inr (v,i,true)

omit [Group Γ] in
theorem read_slot (f : Field S m C k) (v : Γ) (r : S ⊕ Fin m) :
    readI f (slotEdge v r) = (f v r).val := by cases r <;> rfl

theorem read_shift (g : Γ) (f : Field S m C k) (e : Traversal Γ S m) :
    readI (g • f) e = readI f (move g⁻¹ e) := by
  rcases e with ⟨v,s⟩|⟨v,i,_|_⟩ <;> rfl

omit [Group Γ] in
theorem read_continuous (e : Traversal Γ S m) :
    Continuous (fun f : Field S m C k => readI f e) := by
  have hc (v : Γ) (r : S ⊕ Fin m) :
      Continuous (fun f : Field S m C k => (f v r).val) :=
    continuous_subtypeVal.comp ((continuous_apply r).comp (Track.read v))
  rcases e with ⟨v,s⟩|⟨v,i,_|_⟩
  · exact hc v (.inl s)
  · exact (hc v (.inr i)).neg
  · exact hc v (.inr i)

local notation "G" => A.network S hs H inc stay

def legalI (b : B) (k : ℕ) (f : Field S m C k) : Prop :=
  (G b).valid (C k) (readI f) ∧
    (∀ e, (G b).src e = (G b).dst e → readI f e = 0) ∧
    ∀ x, (G b).divergence (readI f) x = (k:ℤ)+1

theorem legal_shift (g : Γ) (b : B) (f : Field S m C k)
    (h : A.legalI hs H inc stay b k f) : A.legalI hs H inc stay (g • b) k (g • f) := by
  obtain ⟨valid,loops,div⟩ := h
  refine ⟨fun e => ?_,fun e h => ?_,fun x => ?_⟩
  · change |readI (g • f) e| ≤ (C k : ℤ) ∧ readI (g • f) (flip S hs e) = _
    rw [read_shift,read_shift,move_flip]
    exact valid _
  · rw [read_shift]
    apply loops
    have s := A.src_move hs H inc stay g⁻¹ (g • b) e
    have d := A.dst_move hs H inc stay g⁻¹ (g • b) e
    rw [inv_smul_smul,h] at s
    rw [inv_smul_smul] at d
    exact s.trans d.symm
  · have eq : readI (g • f) = fun e => readI f (move g⁻¹ e) := funext (read_shift _ _)
    rw [eq,A.moved_div hs H inc stay,inv_smul_smul,div]

variable [ContinuousConstSMul Γ B]

theorem legal_closed (C : ℕ → ℕ) (k : ℕ) :
    IsClosed {p : B × Field S m C k | A.legalI hs H inc stay p.1 k p.2} := by
  have rc (e : Traversal Γ S m) : IsLocallyConstant
      (fun p : B × Field S m C k => readI p.2 e) :=
    (IsLocallyConstant.iff_continuous _).mpr ((read_continuous e).comp continuous_snd)
  have sc (e : Traversal Γ S m) : IsLocallyConstant
      (fun p : B × Field S m C k => (G p.1).src e) :=
    (A.tail_local S e).comp_continuous continuous_fst
  have dv (x : Γ) : IsLocallyConstant
      (fun p : B × Field S m C k => (G p.1).divergence (readI p.2) x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have ev : ∀ᶠ q in 𝓝 p, ∀ e ∈ (G p.1).out x, readI q.2 e = readI p.2 e :=
      (eventually_all_finset _).mpr fun e _ => (rc e).eventually_eq p
    filter_upwards [ev,((A.out_local S hs H inc stay x).comp_continuous
      (continuous_fst (Y := Field S m C k))).eventually_eq p] with q he hq
    unfold Network.divergence
    change (G q.1).out x = (G p.1).out x at hq
    rw [hq]
    exact sum_congr rfl he
  simp only [legalI,Network.valid,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun e => ?_) (IsClosed.inter
    (isClosed_iInter fun e => ?_) (isClosed_iInter fun x => ((dv x).isClopen_fiber _).isClosed))
  · exact IsClosed.inter (isClosed_le (rc e).continuous.abs continuous_const)
      (isClosed_eq (rc (flip S hs e)).continuous (rc e).continuous.neg)
  have loc : IsLocallyConstant (fun p : B × Field S m C k =>
      (G p.1).src e = (G p.1).dst e → readI p.2 e = 0) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    filter_upwards [(rc e).eventually_eq p,(sc e).eventually_eq p,
      (sc (flip S hs e)).eventually_eq p] with q h a d
    change ((G q.1).src e = (G q.1).src (flip S hs e) → readI q.2 e = 0) = _
    rw [h,a,d]
    rfl
  simpa using (loc.isClopen_fiber True).isClosed

/-- The actual Case I graph, endpoint function and legal bounded rows. -/
def rulesI (C : ℕ → ℕ) : Rules Γ B (formatI S m C) where
  endAt b _ v r := (G b).dst (slotEdge v r)
  legal := A.legalI hs H inc stay
  closed := A.legal_closed hs H inc stay C
  shift g b _ f := A.legal_shift hs H inc stay g b f


section Record

variable {Y : Type} [TopologicalSpace Y] {b : B} {f : Traversal Γ S m → ℤ}

/-- Store one bounded value per forward slot. -/
def recordI (k : ℕ) (h : ∀ e, |f e| ≤ (C k : ℤ)) : Field S m C k :=
  fun v r => ⟨f (slotEdge v r),abs_le.mp (h _)⟩

omit [ContinuousConstSMul Γ B] in
theorem read_recordI (valid : (G b).valid (C k) f) :
    readI (recordI k (fun e => (valid e).1)) = f := by
  funext e
  rcases e with ⟨v,s⟩|⟨v,i,_|_⟩
  · rfl
  · exact (valid (.inr (v,i,true))).2.symm
  · rfl

omit [Group Γ] in
theorem record_continuous {f : Y → Traversal Γ S m → ℤ}
    (h : ∀ y e, |f y e| ≤ (C k : ℤ)) (cf : Continuous f) :
    Continuous (fun y => recordI k (h y)) :=
  continuous_pi fun v => continuous_pi fun r =>
    ((continuous_apply (slotEdge v r)).comp cf).subtype_mk _

omit [ContinuousConstSMul Γ B] in
theorem record_legal (valid : (G b).valid (C k) f)
    (loops : ∀ e, (G b).src e = (G b).dst e → f e = 0)
    (div : ∀ x, (G b).divergence f x = (k:ℤ)+1) :
    A.legalI hs H inc stay b k (recordI k (fun e => (valid e).1)) := by
  rw [legalI,A.read_recordI hs H inc stay valid]
  exact ⟨valid,loops,div⟩

end Record
end Paper6.Flow.Graph
