import Paper6.InsertActualBoard
import Paper6.BoardPattern

/-! # §§4–6. Numerical and marking inputs in Case I -/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  (D : Proper (S ∪ A.T.image Inv.inv))

local notation "NG" => A.network S hs H inc stay

/-- Outgoing fixed steps, forward arrow labels and incoming tags
occupy distinct slots of the degree bound, even in the presence of loops. -/
theorem degree_bound (b : B) (x : Γ) :
    ((NG b).out x).card ≤ S.card + m + ℓ := by
  let code : Traversal Γ S m → S ⊕ Fin m ⊕ Fin ℓ
    | .inl (_,s) => .inl s
    | .inr (_,i,true) => .inr (.inl i)
    | .inr (v,i,false) => .inr (.inr (A.tag i (v⁻¹ • b)))
  have inj : Set.InjOn code ((NG b).out x : Set (Traversal Γ S m)) := by
    intro e he d hd h
    have eq := (((NG b).mem x e).mp he).trans (((NG b).mem x d).mp hd).symm
    rcases e with ⟨v,s⟩|⟨v,i,_|_⟩ <;> rcases d with ⟨w,t⟩|⟨w,j,_|_⟩ <;>
      simp only [code,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
    · exact congrArg Sum.inl (Prod.ext eq h)
    · obtain ⟨rfl,rfl⟩ := A.inj b v w i j h eq
      rfl
    · exact congrArg Sum.inr (Prod.ext eq (Prod.ext h rfl))
  simpa [Nat.add_assoc] using card_le_card_of_injOn code (fun _ _ => mem_univ _) inj

theorem net_expands (b : B) :
    (A.netCounts hs H inc stay D b).Expands ((m-ℓ : ℕ) : ℝ) := by
  apply (NG b).expansion_counts (A.length_le hs H inc stay D b)
  intro U
  rw [mul_comm]
  exact_mod_cast A.boundary_lower S hs H inc stay b U

variable [ContinuousConstSMul Γ B] (C : ℕ → ℕ) {h : ℕ}
  (big : 6 < m-ℓ) (room : ((S.card + m + ℓ : ℕ) : ℝ) - ((m-ℓ : ℕ) : ℝ) + 2 ≤ 2*h)

local notation "P" => A.rulesI hs H inc stay C

/-- The instance of the marking recursion for the actual bounded rows.
The extra lower bound on the radius is chosen after a single insertion. -/
def setupI (big : 6 < m-ℓ)
    (room : ((S.card + m + ℓ : ℕ) : ℝ) - ((m-ℓ : ℕ) : ℝ) + 2 ≤ 2*h) :
    MarkSetup D (P).readings where
  Δ := S.card + m + ℓ
  η := (m-ℓ : ℕ)
  h := h
  G := A.netCounts hs H inc stay D
  hd b := (NG b).bounded_counts (A.length_le hs H inc stay D b) (A.degree_bound hs H inc stay b)
  he := A.net_expands hs H inc stay D
  hη := by exact_mod_cast big
  hh := room
  C := A.incidence D
  cc b U := A.incidence_clopen D b U
  cm := A.incidence_self D
  agree := A.net_agree hs H inc stay D
  target := (P).target
  lower _ _ := 0
  pat := (P).pattern
  closed := (P).pattern_closed
  rows _ _ _ _ f _ := (P).pattern_rows f

/-- The translated witness row, in the traversal convention of §9.1. -/
def copyI (w : ℕ → (P).space) (k i : ℕ) (g : Γ) (e : Traversal Γ S m) : ℤ :=
  readI ((w i).val.2.2 k) (move g⁻¹ e)

theorem endpoint_move (g : Γ) (b : B) (k : ℕ) (v : Γ) (r : S ⊕ Fin m) :
    (P).endAt (g • b) k (g*v) r = g * (P).endAt b k v r := by
  rcases r with r|r
  · exact A.dst_move hs H inc stay g b (slotEdge v (.inl r))
  exact A.dst_move hs H inc stay g b (slotEdge v (.inr r))

theorem endpoint_local (k : ℕ) (v : Γ) (r : S ⊕ Fin m) :
    IsLocallyConstant fun b => (P).endAt b k v r :=
  A.tail_local S (flip S hs (slotEdge v r))

end Paper6.Flow.Graph
