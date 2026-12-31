import Paper9.OrbitGb

/-! The closure of an orbit of a finite-index normal subgroup is
a clopen minimal component. We prove minimality directly by finite powers. -/

open Set
noncomputable section
namespace Paper9.OrbitG
open Embed

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {W : Subgroup G}

def piece (W : Subgroup G) (x : X) := closure (MulAction.orbit W x)

omit [ContinuousConstSMul G X] in
theorem piece_self (W : Subgroup G) (x : X) : x ∈ piece W x :=
  subset_closure ⟨1,one_smul _ _⟩

theorem piece_move [W.Normal] {x z : X} (g : G) (h : z ∈ piece W x) :
    g • z ∈ piece W (g • x) := by
  have sub : MulAction.orbit W x ⊆ (fun y => g • y) ⁻¹' (piece W (g • x)) := by
    rintro _ ⟨w,rfl⟩
    apply subset_closure
    refine ⟨⟨_,Subgroup.Normal.conj_mem _ w.property g⟩,?_⟩
    change (g*w.val*g⁻¹) • g • x = g • w.val • x
    rw [mul_smul,inv_smul_smul,mul_smul]
  exact (isClosed_closure.preimage (continuous_const_smul g)).closure_subset
    (closure_mono sub h)

theorem piece_sub {x z : X} (h : z ∈ piece W x) : piece W z ⊆ piece W x := by
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨w,rfl⟩
  have sub : MulAction.orbit W x ⊆ (fun y => w.val • y) ⁻¹' (piece W x) := by
    rintro _ ⟨u,rfl⟩
    exact subset_closure ⟨w*u,mul_smul ..⟩
  exact (isClosed_closure.preimage (continuous_const_smul w.val)).closure_subset
    (closure_mono sub h)

omit [ContinuousConstSMul G X] in
theorem piece_cover [W.FiniteIndex] (hm : MulAction.IsMinimal G X) (x : X) :
    ∃ R : Finset G, ∀ z : X, ∃ r ∈ R, z ∈ piece W (r • x) := by
  obtain ⟨R,_,rep⟩ := representatives W
  have cl : IsClosed (⋃ r ∈ (R : Set G), piece W (r • x)) :=
    R.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  have sub : MulAction.orbit G x ⊆ ⋃ r ∈ (R : Set G), piece W (r • x) := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨r,hr,w,rfl⟩ := rep g
    exact mem_iUnion₂.mpr ⟨r,hr,subset_closure ⟨w,(mul_smul w.val r x).symm⟩⟩
  refine ⟨R,fun z => ?_⟩
  obtain ⟨r,h,a⟩ := mem_iUnion₂.mp (cl.closure_subset (closure_mono sub ((hm.dense_orbit x) z)))
  exact ⟨r,h,a⟩

variable [W.Normal] [W.FiniteIndex]

theorem piece_inv {x : X} {g : G} (h : g • x ∈ piece W x) : g⁻¹ • x ∈ piece W x := by
  have step (n : ℕ) : g ^ n • x ∈ piece W x := by
    induction n with
    | zero => simpa using piece_self W x
    | succ n ih =>
      rw [pow_succ',mul_smul]
      exact piece_sub h (piece_move g ih)
  obtain ⟨n,hn,_,u⟩ := Subgroup.exists_pow_mem_of_index_ne_zero W.index_ne_zero g
  let w : W := ⟨_,W.inv_mem u⟩
  have e : (w : G) * g ^ (n-1) = g⁻¹ := by
    change (g^n)⁻¹ * _ = _
    apply mul_right_cancel (b := g)
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hn,inv_mul_cancel,inv_mul_cancel]
  rw [← e,mul_smul]
  exact piece_sub (step _) (subset_closure ⟨w,rfl⟩)

theorem piece_eq (hm : MulAction.IsMinimal G X) {x z : X} (h : z ∈ piece W x) :
    piece W z = piece W x := by
  apply Subset.antisymm (piece_sub h)
  obtain ⟨R,rep⟩ := piece_cover (W := W) hm z
  obtain ⟨g,_,a⟩ := rep x
  have b : g⁻¹ • x ∈ piece W z := by simpa using piece_move g⁻¹ a
  have c := piece_inv (piece_sub h b)
  rw [inv_inv] at c
  apply piece_sub
  have d : g⁻¹ • g • x ∈ piece W (g⁻¹ • x) := piece_move _ c
  rw [inv_smul_smul] at d
  exact piece_sub b d

theorem piece_clopen (hm : MulAction.IsMinimal G X) (x : X) : IsClopen (piece W x) := by
  obtain ⟨R,rep⟩ := piece_cover (W := W) hm x
  let S := {r ∈ (R : Set G) | piece W (r • x) ≠ piece W x}
  have eq : (piece W x)ᶜ = ⋃ r ∈ S, piece W (r • x) := by
    ext y
    constructor
    · intro h
      obtain ⟨r,hr,a⟩ := rep y
      exact mem_iUnion₂.mpr ⟨r,⟨hr,fun e => h (e ▸ a)⟩,a⟩
    intro h k
    obtain ⟨r,hr,a⟩ := mem_iUnion₂.mp h
    exact hr.2 ((piece_eq hm a).symm.trans (piece_eq hm k))
  refine ⟨isClosed_closure,isClosed_compl_iff.mp ?_⟩
  rw [eq]
  exact (R.finite_toSet.subset (show S ⊆ _ from fun _ h => h.1)).isClosed_biUnion
    fun _ _ => isClosed_closure

end Paper9.OrbitG
