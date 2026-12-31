import Paper9.Classification

/-! Abstract and §5. On the binary shift, a clopen test for a given
translation at a given stage uses only finitely many coordinates.
The set may depend on the translation and the stage. -/

open Set TopologicalSpace
open scoped Classical
namespace Paper9
variable {G : Type}

private lemma patch_open (F : Finset G) (x : G → Bool) :
    IsOpen {y : G → Bool | ∀ g ∈ F, y g = x g} := by
  rw [show {y : G → Bool | ∀ g ∈ F, y g = x g} =
    ⋂ g ∈ F, (fun y : G → Bool => y g) ⁻¹' {x g} by ext; simp]
  exact isOpen_biInter_finset fun g _ =>
    (isOpen_discrete _).preimage (continuous_apply g)

/-- Compactness gives one test set for the whole clopen. In reverse
both answers are open. -/
theorem clopen_iff_finite_coordinates (U : Set (G → Bool)) :
    IsClopen U ↔ ∃ F : Finset G, ∀ x y : G → Bool,
      (∀ g ∈ F, x g = y g) → (x ∈ U ↔ y ∈ U) := by
  constructor
  · intro hu
    choose A hA using fun x : U => Shift.cylinder hu.2 x.property
    let V (x : U) := {y : G → Bool | ∀ g ∈ A x, y g = x.val g}
    obtain ⟨T,t⟩ := hu.1.isCompact.elim_finite_subcover V (fun x => patch_open _ _)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,fun _ _ => rfl⟩)
    have pass (x y : G → Bool) (e : ∀ g ∈ T.biUnion A, x g = y g) (h : x ∈ U) :
        y ∈ U := by
      obtain ⟨a,m,q⟩ := mem_iUnion₂.mp (t h)
      exact hA a y fun g hg => (e g (Finset.mem_biUnion.mpr ⟨a,m,hg⟩)).symm.trans (q g hg)
    exact ⟨T.biUnion A,fun x y e => ⟨pass x y e,pass y x fun g hg => (e g hg).symm⟩⟩
  · rintro ⟨F,test⟩
    have op (W : Set (G → Bool))
        (h : ∀ x y : G → Bool, (∀ g ∈ F, x g = y g) → (x ∈ W ↔ y ∈ W)) :
        IsOpen W := by
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      exact ⟨_,fun y hy => (h y x hy).mpr hx,patch_open F x,fun _ _ => rfl⟩
    exact ⟨isOpen_compl_iff.mp (op Uᶜ fun x y eq => not_congr (test x y eq)),op U test⟩

/-- The binary-shift statement in the abstract. One can take full
equivalence relations at every stage. -/
theorem binary_finite_tests (G : Type) [Group G] [Countable G] :
    (∃ R : ℕ → (G → Bool) → (G → Bool) → Prop,
      (∀ n, Equivalence (R n)) ∧
      (∀ n x, {y | R n x y}.Finite) ∧
      (∀ n g, ∃ F : Finset G, ∀ x y : G → Bool,
        (∀ a ∈ F, x a = y a) → (R n x (binaryShift g x) ↔ R n y (binaryShift g y))) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y, (∃ n, R n x y) ↔ ∃ g, binaryShift g x = y) ↔ CentralPruefer G := by
  rw [← binary_iff_central]
  constructor
  · rintro ⟨R,e,f,t,i,u⟩
    exact ⟨R,fun n => ⟨fun ⦃_ _⦄ h => (e n).symm h,
      fun ⦃_ _ _⦄ h k => (e n).trans h k,
      fun {x y} h => (u x y).mp ⟨n,h⟩,f n,fun g => (clopen_iff_finite_coordinates _).mpr
        (t n g)⟩,i,u⟩
  · intro h
    let : MulAction G (G → Bool) :=
      { smul := binaryShift, one_smul := binaryShift_one, mul_smul := binaryShift_mul }
    let : ContinuousConstSMul G (G → Bool) := ⟨continuous_binaryShift⟩
    obtain ⟨hf,hI⟩ := h.localTest.necessary
    obtain ⟨R,e,c,i,u⟩ := universal_exhaustion (X := G → Bool) hf hI
    exact ⟨R,e,fun n => (c n).finite,fun n g =>
      (clopen_iff_finite_coordinates _).mp ((c n).clopen g),i,u⟩

end Paper9
