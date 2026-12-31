import FiniteSeries.Record

/-! # §2.3. Conjugates, finite error groups and the descending chain -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

/-- Concrete generators of Dᵢ in equation (1). -/
def Err (U : Finset G) (S : Alphabet G) (i : ℕ) : Set G :=
  {g | ∃ w ∈ S.T^i, ∃ u ∈ U, w*u*w⁻¹ = g}

def Gen (U : Finset G) (S : Alphabet G) (i : ℕ) := Subgroup.closure (Err U S i)

/-- Generate directly by K and the conjugates. This avoids forming
a product of two subgroups before proving normalization. -/
def J (K : Subgroup G) (U : Finset G) (S : Alphabet G) (i : ℕ) :=
  Subgroup.closure ((↑K : Set G) ∪ Err U S (2*i))

variable {K N : Subgroup G} {U : Finset G} {S : Alphabet G}

theorem err_finite (U : Finset G) (S : Alphabet G) (i : ℕ) : (Err U S i).Finite := by
  apply (((S.T^i)*U*(S.T^i)⁻¹).finite_toSet).subset
  rintro _ ⟨w,hw,u,hu,rfl⟩
  exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,hw,_,hu,rfl⟩,_,
    Finset.mem_inv.mpr ⟨_,hw,rfl⟩,rfl⟩

theorem err_mono (U : Finset G) (S : Alphabet G) : Monotone (Err U S) := by
  rintro i j h g ⟨w,hw,u,hu,rfl⟩
  exact ⟨_,Finset.pow_subset_pow_right S.one h hw,_,hu,rfl⟩

theorem gen_mono (U : Finset G) (S : Alphabet G) : Monotone (Gen U S) :=
  fun _ _ l => Subgroup.closure_mono (err_mono U S l)

theorem j_mono (K : Subgroup G) (U : Finset G) (S : Alphabet G) :
    Monotone (J K U S) := fun _ _ l => Subgroup.closure_mono
      (union_subset_union_right _ (err_mono U S (Nat.mul_le_mul_left _ l)))

theorem k_sub (K : Subgroup G) (U : Finset G) (S : Alphabet G) (i : ℕ) :
    K ≤ J K U S i := fun _ h => Subgroup.subset_closure (.inl h)

theorem gen_sub (K : Subgroup G) (U : Finset G) (S : Alphabet G) (i : ℕ) :
    Gen U S (2*i) ≤ J K U S i := Subgroup.closure_mono subset_union_right

theorem add_letter {i : ℕ} {w : G} (hw : w ∈ S.T) {x : G} (hx : x ∈ Gen U S i) :
    w*x*w⁻¹ ∈ Gen U S (i+1) := by
  induction hx using Subgroup.closure_induction with
  | mem x e =>
    obtain ⟨v,hv,u,hu,rfl⟩ := e
    apply Subgroup.subset_closure
    exact ⟨w*v,by rw [pow_succ'];exact Finset.mem_mul.mpr ⟨_,hw,_,hv,rfl⟩,
      _,hu,by group⟩
  | one => simp
  | mul x y _ _ a b =>
    rw [show w*(x*y)*w⁻¹ = w*x*w⁻¹*(w*y*w⁻¹) by group]
    exact (Gen _ _ _).mul_mem a b
  | inv x _ a =>
    rw [show w*x⁻¹*w⁻¹ = (w*x*w⁻¹)⁻¹ by group]
    exact (Gen _ _ _).inv_mem a

/-- Pushing the K factor to the right costs one extra letter in D.
The induction remembers stability after every conjugation by K. -/
theorem decompose (sk : ∀ a ∈ K, a ∈ S.T) {i : ℕ} {x : G} (hx : x ∈ J K U S i) :
    ∃ b ∈ K, x*b⁻¹ ∈ Gen U S (2*i+1) := by
  let E := Gen U S (2*i+1)
  have split : ∃ b ∈ K, ∀ c ∈ K, c*(x*b⁻¹)*c⁻¹ ∈ E := by
    induction hx using Subgroup.closure_induction with
    | mem x e =>
      rcases e with h|h
      · exact ⟨_,h,by simp⟩
      refine ⟨1,K.one_mem,fun c hc => ?_⟩
      simpa only [inv_one,mul_one] using add_letter (sk c hc)
        (show x ∈ Gen U S (2*i) from Subgroup.subset_closure h)
    | one => exact ⟨1,K.one_mem,by simp⟩
    | mul x y _ _ a b =>
      obtain ⟨p,hp,ep⟩ := a
      obtain ⟨q,hq,eq⟩ := b
      refine ⟨_,K.mul_mem hp hq,fun c hc => ?_⟩
      rw [show c*(x*y*(p*q)⁻¹)*c⁻¹ =
        (c*(x*p⁻¹)*c⁻¹)*(c*p*(y*q⁻¹)*(c*p)⁻¹) by group]
      exact E.mul_mem (ep c hc) (eq _ (K.mul_mem hc hp))
    | inv x _ a =>
      obtain ⟨p,hp,ep⟩ := a
      refine ⟨_,K.inv_mem hp,fun c hc => ?_⟩
      rw [show c*(x⁻¹*p⁻¹⁻¹)*c⁻¹ = (c*p⁻¹*(x*p⁻¹)*(c*p⁻¹)⁻¹)⁻¹ by group]
      exact E.inv_mem (ep _ (K.mul_mem hc (K.inv_mem hp)))
  obtain ⟨b,hb,h⟩ := split
  exact ⟨b,hb,by simpa using h 1 K.one_mem⟩

/-- A list of representatives modulo KN which contains the tested
moves and is closed under right multiplication by K modulo KN. -/
def Width (K N : Subgroup G) (T W : Finset G) :=
  T ⊆ W ∧ ∀ t ∈ W, ∀ a ∈ K, ∃ u ∈ W, ∃ b ∈ K, t*a*u⁻¹*b⁻¹ ∈ N

variable {T W : Finset G}

theorem chain_step (sk : ∀ a ∈ K, a ∈ S.T) (sw : W ⊆ S.T)
    (errors : ∀ t ∈ W, ∀ a ∈ K, ∃ u ∈ W, ∃ b ∈ K, t*a*u⁻¹*b⁻¹ ∈ U)
    (i : ℕ) : Descent (J K U S i) (J K U S (i+1)) W := by
  intro t ht a ha
  obtain ⟨b,hb,h⟩ := decompose sk ha
  obtain ⟨u,hu,p,hp,herr⟩ := errors t ht b hb
  let L := J K U S (i+1)
  have e : t*b*u⁻¹*p⁻¹ ∈ L := gen_sub K U S _
    (Subgroup.subset_closure ⟨1,Finset.one_mem_pow S.one,_,herr,by simp⟩)
  have v : t*(a*b⁻¹)*t⁻¹ ∈ L := gen_sub K U S _
    (gen_mono U S (by omega : 2*i+1+1 ≤ 2*(i+1)) (add_letter (sw ht) h))
  exact ⟨u,hu,_,L.mul_mem (L.mul_mem v e) (k_sub K U S _ hp),by group⟩

end Paint
end FiniteSeries
