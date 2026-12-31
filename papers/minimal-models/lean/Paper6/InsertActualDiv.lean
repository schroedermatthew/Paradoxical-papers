import Paper6.InsertActualPartial

/-! # §7.1. Divergence of the stored Case I values -/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board

variable {Γ B X : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)

local notation "G" => A.network S hs H inc stay


/-- The three lists count the traversals with source 1 exactly once. -/
def rootEdge (b : B) : S ⊕ Fin m ⊕ (A.incoming b) → Traversal Γ S m
  | .inl s => .inl (1,s)
  | .inr (.inl i) => .inr (1,i,true)
  | .inr (.inr e) => .inr (e.val.2.val,e.val.1,false)

theorem rootEdge_inj (b : B) : Function.Injective (A.rootEdge (S := S) b) := by
  rintro (s|i|e) (t|j|d) h <;> simp only [rootEdge,Sum.inl.injEq,Sum.inr.injEq,
    Prod.mk.injEq,reduceCtorEq,true_and,and_true,and_false] at h ⊢
  · exact h
  · exact h
  exact Subtype.ext (Prod.ext h.2 (Subtype.ext h.1))

theorem rootEdge_out (b : B) :
    univ.image (A.rootEdge (S := S) b) = (G b).out 1 := by
  ext e
  rw [mem_image,(G _).mem]
  constructor
  · rintro ⟨s|i|d,_,rfl⟩
    · rfl
    · rfl
    exact (A.mem_incoming _ _).mp d.property
  rcases e with ⟨v,s⟩|⟨v,i,_|_⟩
  · change v = 1 → _
    rintro rfl
    exact ⟨.inl s,mem_univ _,rfl⟩
  · intro hv
    have eq : v = A.step i (v⁻¹ • b) := mul_inv_eq_one.mp hv
    have mem : v ∈ A.T := eq.symm ▸ A.mem i _
    let d : A.Candidate := (i,⟨v,mem⟩)
    exact ⟨.inr (.inr ⟨d,(A.mem_incoming _ _).mpr hv⟩),mem_univ _,rfl⟩
  · change v = 1 → _
    rintro rfl
    exact ⟨.inr (.inl i),mem_univ _,rfl⟩

theorem root_div (b : B) {C : ℤ} {f : Traversal Γ S m → ℤ} (hf : (G b).valid C f) :
    (G b).divergence f 1 = (∑ s : S, f (.inl (1,s))) +
      ((∑ i, f (.inr (1,i,true))) - ∑ d ∈ A.incoming b, f (.inr (d.2.val,d.1,true))) := by
  rw [Network.divergence,← A.rootEdge_out hs H inc stay,sum_image (A.rootEdge_inj b).injOn,
    Fintype.sum_sum_type,Fintype.sum_sum_type,← sum_attach (A.incoming b)
      (fun d => f (.inr (d.2.val,d.1,true))),sub_eq_add_neg,← sum_neg_distrib]
  exact congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl fun d _ =>
    (hf (.inr (d.val.2.val,d.val.1,true))).2))

/-- Apply the root formula in translated coordinates. -/
theorem at_vertex (b : B) {C : ℤ} {f : Traversal Γ S m → ℤ} (hf : (G b).valid C f)
    (v : Γ) :
    (G b).divergence f v = (∑ s : S, f (.inl (v,s))) +
      ((∑ i, f (.inr (v,i,true))) -
        ∑ d ∈ A.incoming (v⁻¹ • b), f (.inr (v*d.2.val,d.1,true))) := by
  have h : (G (v⁻¹ • b)).valid C (fun e => f (move v e)) := by
    intro e
    change _ ∧ f (move v (flip S hs e)) = _
    rw [move_flip]
    exact hf _
  have eq := A.root_div hs H inc stay (v⁻¹ • b) h
  rw [A.moved_div hs H inc stay,smul_inv_smul,mul_one] at eq
  simpa only [move,mul_one] using eq

variable [TopologicalSpace X] [MulAction Γ X] (p : C(X,B))
  (hp : ∀ (g : Γ) x, p (g • x) = g • p x)

theorem pull_end (x : X) (v : Γ) (i : Fin m) :
    (A.pullback p hp).endAt x v i = A.endAt (p x) v i := by
  simp only [endAt,pullback,hp]

theorem pull_stay (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H) :
    ∀ x v i, v⁻¹ * (A.pullback p hp).endAt x v i ∈ H :=
  fun x v i => by rw [A.pull_end p hp]; exact stay _ _ _

theorem pull_network (x : X) :
    (A.pullback p hp).network S hs H inc (A.pull_stay H p hp stay) x = G (p x) := by
  have eq : (A.pullback p hp).tail S x = A.tail S (p x) := by
    funext e
    rcases e with ⟨v,s⟩|⟨v,i,_|_⟩
    · rfl
    · exact A.pull_end p hp _ _ _
    · rfl
  unfold network
  simp only [eq]
  rfl

end Paper6.Flow.Graph
