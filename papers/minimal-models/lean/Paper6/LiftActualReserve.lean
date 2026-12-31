import Paper6.LiftActualComplete

/-! # Arbitrary reserved bits on a single orbit (§7.1)

Simultaneously prescribe the reserved arrow at every exterior vertex
of each layer of both copies. The resulting choice on an orbit has no
measurability requirement. -/

noncomputable section
namespace Paper6.Lift.Copies
open Classical Finset Paper5.Exterior Paper5.Reduction Paper6.Flow

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {k m n ℓ h q : ℕ} {d : Basis Γ m} {A : Graph Γ X n ℓ}
  {S : Finset Γ} {D : Proper S} {hs : d.S ⊆ S} {ha : ∀ s ∈ A.T, s⁻¹ ∈ S}
  (u : Bool → PreRow A d (k+1) q)
  (count : ∀ b, (u b).Counts D hs ha h) (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h)
  (p : ∀ b, (u b).p = target q b)

include p in
theorem arbitrary_bits (hf : Paper1.IsFreeAction Γ X) (x : X)
    (bits : Bool → Fin (k+1) → Γ → Bool) :
    ∃ r : Row Γ m n k, legal A d q x k r ∧ Keeps u x r ∧
      ∀ b i v (hv : v⁻¹ • x ∉ (u b).P),
        let s := (A.available (u b).P (v⁻¹ • x)).min'
          (((u b).outside (count b) big i).nonempty _ hv)
        (r v (b,i,.inr s)).val = (bits b i v).toNat := by
  let site := fun v : Γ => v⁻¹ • x
  have inj : Function.Injective site := by
    intro v w e
    have fixed : (v*w⁻¹) • x = x := by
      rw [mul_smul,← show v⁻¹ • x = w⁻¹ • x from e,smul_inv_smul]
    exact mul_inv_eq_one.mp (hf _ _ fixed)
  let bit (b i) := Function.extend site (bits b i) (fun _ => false)
  let a (b i) := ((u b).prescription (count b) big i).complete (bit b i)
  have ok : Solves u count big a :=
    fun b i => ((u b).prescription (count b) big i).solves (bit b i)
  have eqv : ∀ b i y g v t, a b i (g • y) (g*v) t = a b i y v t := by
    intros
    simp [a,Graph.Prescription.complete,Graph.Exterior.row_eqv,mul_smul]
  refine ⟨_,pack_legal u count big a ok p eqv x,pack_keeps u count big a ok x,?_⟩
  intro b i v hv s
  let T := (u b).outside (count b) big i
  let F := (u b).prescription (count b) big i
  have e : bit b i (v⁻¹ • x) = bits b i v := inj.extend_apply _ _ v
  change F.initial (v⁻¹ • x) s + T.row (bit b i) x v s = _
  rw [F.blank _ _ (min'_mem _ _),zero_add,T.row_bit (bit b i) x v hv,e]

end Paper6.Lift.Copies
