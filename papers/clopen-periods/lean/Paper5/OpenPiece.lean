import Paper5.Comparison
import Paper4.Rows

/-! # An open piece and closed pieces (§2.2)

The inverse of an embedding of a stack gives disjoint sources whose images
fill all the targets. The open piece absorbs the unused source points.
-/

noncomputable section
open Classical Finset Paper4
namespace Paper5
variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] {m : ℕ}

theorem Fits.packing (h : Fits Γ X m 1) :
    ∃ (J : Type) (_ : Fintype J) (row : J → Fin m) (s : J → Γ) (P : J → Set X),
      IsPacking Set.univ row s P ∧ ∀ i, IsClopen (P i) := by
  obtain ⟨d, _, J, _, A, g, ha, hp, hq⟩ := h
  let B (i : J) := motion (g i) '' A i
  let U := fun t : Fin m × J => A t.2 ∩ {y | number A t.2 y = t.1.val}
  let P := fun t : Fin m × J => motion (g t.2) '' U t
  have cov (x : X) : ∃! i, x ∈ B i := by
    have h₁ : ∑ i, stack (B i) 1 x = 1 := hq x
    obtain ⟨i, ⟨hi,_⟩, hu⟩ := (number_props B x 0).2 (by omega)
    refine ⟨i, hi, fun j hj => hu j ⟨hj,?_⟩⟩
    have := (number_props B x 0).1 j hj
    omega
  refine ⟨Fin m × J, inferInstance, Prod.fst, fun t => (g t.2)⁻¹, P,
    ⟨fun _ => Set.subset_univ _, ?_, fun _ _ _ => Set.mem_univ _, ?_⟩, ?_⟩
  · rintro _ ⟨a,i⟩ ⟨b,j⟩ ⟨y,⟨hy,he⟩,rfl⟩ ⟨z,⟨hz,hf⟩,e⟩
    have hij := (cov (motion (g i) y)).unique (show motion (g i) y ∈ B i from ⟨_,hy,rfl⟩) (show motion (g i) y ∈ B j from ⟨_,hz,e⟩)
    subst j
    obtain rfl := (motion (g i)).injective e
    exact Prod.ext (Fin.ext (he.symm.trans hf)) rfl
  · intro a y _
    have hl : a.val < ∑ i, stack (A i) 1 y := by
      rw [hp]
      exact a.isLt.trans_le (Nat.le_add_right _ _)
    obtain ⟨i,hi,hu⟩ := (number_props A y a.val).2 hl
    simp only [inv_inv]
    refine ⟨(a,i),⟨rfl, y, hi, rfl⟩,?_⟩
    rintro ⟨b,j⟩ ⟨hb,z,hz,e⟩
    obtain rfl := (motion (g j)).injective e
    cases (show b = a from hb)
    exact Prod.ext rfl (hu j hz)
  · intro t
    exact clopen_move ((ha t.2).inter ((number_lc A ha t.2).isClopen_fiber _)) _

/-- One distinguished open source piece, the rest closed. Empty slots
may be dropped. The row tags and group elements are fixed on each piece. -/
def OneOpen (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X] (m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (row : Option J → Fin m) (s : Option J → Γ) (P : Option J → Set X),
    IsSolution Set.univ row s P ∧ IsOpen (P none) ∧ ∀ i, IsClosed (P (some i))

theorem packing_to_open {J : Type} [Fintype J] {row : J → Fin m} {s : J → Γ} {P : J → Set X}
    (h : IsPacking Set.univ row s P) (hp : ∀ i, IsClopen (P i)) (a : Fin m) : OneOpen Γ X m := by
  let L := (⋃ i, P i)ᶜ
  let step (U : Set X) := ⋃ i, {x | x ∈ P i ∧ row i = a ∧ s i • x ∈ U}
  let E := ⋃ n : ℕ, (step^[n]) L
  have hL : IsOpen L := (isClopen_iUnion_of_finite hp).compl.isOpen
  have hE : IsOpen E := by
    apply isOpen_iUnion
    intro n
    induction n with
    | zero => exact hL
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply isOpen_iUnion
      intro i
      by_cases hr : row i = a
      · simp only [hr, true_and]
        exact (hp i).2.inter (ih.preimage (continuous_const_smul (s i)))
      · simp [hr]
  have h0 : L ⊆ E := Set.subset_iUnion (fun n : ℕ => step^[n] L) 0
  have back (i : J) (x : X) (hx : x ∈ P i) :
      x ∈ E ↔ row i = a ∧ s i • x ∈ E := by
    constructor
    · intro he
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp he
      cases n with
      | zero => exact False.elim (hn (Set.mem_iUnion.mpr ⟨i,hx⟩))
      | succ n =>
        rw [Function.iterate_succ_apply'] at hn
        obtain ⟨j,hj,r,k⟩ := Set.mem_iUnion.mp hn
        obtain rfl := h.disjoint x i j hx hj
        exact ⟨r,Set.mem_iUnion.mpr ⟨n,k⟩⟩
    · rintro ⟨r,he⟩
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp he
      refine Set.mem_iUnion.mpr ⟨n+1,?_⟩
      rw [Function.iterate_succ_apply']
      exact Set.mem_iUnion.mpr ⟨i,hx,r,hn⟩

  let R : Option J → Fin m := fun z => Option.elim z a row
  let G : Option J → Γ := fun z => Option.elim z 1 s
  let Q : Option J → Set X := fun z => Option.elim z E (fun i => P i \ E)
  refine ⟨J, inferInstance, R, G, Q, ⟨⟨fun _ => Set.subset_univ _, ?_,
    fun _ _ _ => Set.mem_univ _, ?_⟩, ?_⟩, hE, fun i => (hp i).1.inter hE.isClosed_compl⟩
  · rintro x (_|i) (_|j) hi hj
    · rfl
    · exact (hj.2 hi).elim
    · exact (hi.2 hj).elim
    · exact congrArg some (h.disjoint _ _ _ hi.1 hj.1)
  · intro b y _
    obtain ⟨i, ⟨hi,hiy⟩, hu⟩ := h.target b y (Set.mem_univ _)
    have none_iff : (R none = b ∧ (G none)⁻¹ • y ∈ Q none) ↔ a = b ∧ y ∈ E := by
      simp [R,G,Q]
    have some_iff (j : J) :
        (R (some j) = b ∧ (G (some j))⁻¹ • y ∈ Q (some j)) ↔
        (row j = b ∧ (s j)⁻¹ • y ∈ P j) ∧ ¬ (a = b ∧ y ∈ E) := by
      change (row j = b ∧ (s j)⁻¹ • y ∈ P j \ E) ↔ _
      by_cases h₁ : (s j)⁻¹ • y ∈ P j
      · simp only [Set.mem_sdiff, back j _ h₁, smul_inv_smul, h₁]
        grind
      · simp [h₁]
    by_cases he : a = b ∧ y ∈ E
    · refine ⟨none, none_iff.mpr he, ?_⟩
      rintro (_|j) hj
      · rfl
      · exact ((some_iff j |>.mp hj).2 he).elim
    · refine ⟨some i, (some_iff i).mpr ⟨⟨hi,hiy⟩,he⟩,?_⟩
      rintro (_|j) hj
      · exact (he (none_iff.mp hj)).elim
      · exact congrArg some (hu _ ((some_iff j).mp hj).1)
  · intro x _
    by_cases hx : x ∈ E
    · exact ⟨none,hx⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, P i from not_not.mp (fun e => hx (h0 e)))
      exact ⟨some i,hi,hx⟩

theorem theoremA_c [CompactSpace X] (h : TwoCopies Γ X) :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      (Equidecomp Γ X i j ↔ (period Γ X : ℤ) ∣ (j : ℤ) - i)) ∧
    ∀ m ≥ 2, OneOpen Γ X m := by
  refine ⟨fun _ _ hi hj => h.fits.classify hi hj, fun m hm => ?_⟩
  obtain ⟨_,_,_,_,_,e,hl⟩ := (h.fits.all m).packing
  exact packing_to_open e hl ⟨0,by omega⟩

end Paper5
