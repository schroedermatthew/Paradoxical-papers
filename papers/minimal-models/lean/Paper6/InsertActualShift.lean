import Paper6.InsertActualSingle
import Paper6.FlowPatch

/-! # §9.4. Recenter the single insertion at a chosen site

The base controls incidence. Its translates carry the same multigraph,
with each arrow and each traversal moved without changing its label.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  {J : ℕ → Shape Γ} {g : Γ} {b : B} {n i k l : ℕ}

local notation "G" => A.network S hs H inc stay

theorem hole_shift (J : ℕ → Shape Γ) (g a : Γ) (i : ℕ) (x : Γ) :
    x ∈ hole J a i ↔ g*x ∈ hole J (g*a) i := by
  rw [mem_hole,mem_hole]
  simp only [mul_assoc,mul_right_inj]

theorem protection_shift (J : ℕ → Shape Γ) {M N : ℕ → Set Γ}
    (g : Γ) (k n : ℕ) (x : Γ) (e : ∀ i a, a ∈ M i ↔ g*a ∈ N i) :
    x ∈ protectedAt J M k n ↔ g*x ∈ protectedAt J N k n := by
  constructor
  · rintro ⟨i,ki,hi,a,ha,hx⟩
    exact ⟨i,ki,hi,g*a,(e i a).mp ha,(hole_shift J g a i x).mp hx⟩
  rintro ⟨i,ki,hi,a,ha,hx⟩
  exact ⟨i,ki,hi,g⁻¹*a,(e i _).mpr (by simpa),(hole_shift J g _ i x).mpr (by simpa)⟩

theorem reach_move {r s : Γ → Γ → Prop} (g : Γ) {x y : Γ}
    (p : Reach r l x y) (step : ∀ v w, r v w → s (g*v) (g*w)) :
    Reach s l (g*x) (g*y) := by
  induction l generalizing y with
  | zero => exact congrArg (g * ·) (show x = y from p)
  | succ l ih =>
    rcases p with p|⟨z,p,e⟩
    · exact .inl (ih p)
    exact (ih p).next (step z y e)

theorem adj_move {x y : Γ} (p : Reach (G b).adj l x y) (g : Γ) :
    Reach (G (g • b)).adj l (g*x) (g*y) := by
  refine reach_move g p ?_
  rintro _ _ ⟨e,rfl,rfl⟩
  exact ⟨move g e,A.src_move hs H inc stay g b e,A.dst_move hs H inc stay g b e⟩

theorem free_back {x y : Γ} {C : ℤ} {P : Set Γ} {f : Traversal Γ S m → ℤ}
    (p : Reach ((G (g • b)).free C P f) l (g*x) (g*y)) :
    Reach ((G b).free C {x | g*x ∈ P} (fun e => f (move g e))) l x y := by
  let s := (G b).free C {x | g*x ∈ P} (fun e => f (move g e))
  suffices Reach s l (g⁻¹*(g*x)) (g⁻¹*(g*y)) by simpa
  refine reach_move g⁻¹ p ?_
  rintro _ _ ⟨a,d,e,rfl,rfl,lt⟩
  refine ⟨?_,?_,move g⁻¹ e,?_,?_,?_⟩
  · exact fun h => a (by simpa using h)
  · exact fun h => d (by simpa using h)
  · simpa using A.src_move hs H inc stay g⁻¹ (g • b) e
  · simpa using A.dst_move hs H inc stay g⁻¹ (g • b) e
  simpa

variable {M : ℕ → Set Γ} {f : Traversal Γ S m → ℤ} {C a : ℤ}

theorem valid_back (v : (G (g • b)).valid C f) :
    (G b).valid C (fun e => f (move g e)) := by
  intro e
  change _ ∧ f (move g (flip S hs e)) = _
  rw [move_flip]
  exact v _

theorem loop_back (v : ∀ e, (G (g • b)).src e = (G (g • b)).dst e → f e = 0)
    (e : Traversal Γ S m) (h : (G b).src e = (G b).dst e) :
    f (move g e) = 0 := by
  apply v
  rw [A.src_move hs H inc stay,A.dst_move hs H inc stay,h]

def back (g : Γ) (M : ℕ → Set Γ) (i : ℕ) := {v | g*v ∈ M i}

theorem back_protection (g : Γ) (x : Γ) :
    x ∈ protectedAt J (back g M) k n ↔ g*x ∈ protectedAt J M k n :=
  protection_shift J g k n x (fun _ _ => Iff.rfl)

theorem touch_move {v : Γ} {e : Traversal Γ S m} (g : Γ) (h : (G b).Touch J v i e) :
    (G (g • b)).Touch J (g*v) i (move g e) := by
  rw [Network.Touch,A.src_move hs H inc stay,A.dst_move hs H inc stay,
    ← hole_shift,← hole_shift]
  exact h

variable {W : ℕ → Γ → Traversal Γ S m → ℤ}

theorem solution_back (s : (G (g • b)).Solution J M n k W C a f)
    (tw : ∀ i g v e, W i (g*v) (move g e) = W i v e) :
    (G b).Solution J (back g M) n k W C a (fun e => f (move g e)) := by
  refine ⟨A.valid_back hs H inc stay s.valid,A.loop_back hs H inc stay s.loops,?_,?_⟩
  · intro x
    rw [A.moved_div hs H inc stay,s.div]
  intro i ki hi v hv e he
  exact (s.fits i ki hi (g*v) hv _ (A.touch_move hs H inc stay g he)).trans (tw _ _ _ _)

theorem path_back {x y : Γ}
    (p : Reach ((G (g • b)).free C (protectedAt J M k n) f) l (g*x) (g*y)) :
    Reach ((G b).free C (protectedAt J (back g M) k n) (fun e => f (move g e))) l x y := by
  rw [show protectedAt J (back g M) k n = {x | g*x ∈ protectedAt J M k n} from
    Set.ext (back_protection g)]
  exact A.free_back hs H inc stay p

end Paper6.Flow.Graph
