import Paper5.TwoForestsSite

/-! # One subgroup for all the compressions (§14.1)

Fix the motions of a single compression from n+1 copies into n.
Iterating inside their subgroup keeps every later edge displacement
in that subgroup, regardless of the number of labels.
-/

noncomputable section
namespace Paper5.Arrows
open Classical

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

/-- A packing by subgroup elements also acts on the ambient group. -/
def Packing.ambient {H : Subgroup Γ} {I L : Type} (A : Packing H X I L) :
    Packing Γ X I L where
  step i x := ((A.step i x).1.val, (A.step i x).2)
  lc i := (A.lc i).comp fun p => (p.1.val,p.2)
  inj i j x y he ha := A.inj i j x y he ha

variable [ContinuousConstSMul Γ X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

/-- Both stacks for every period use only words in one finite set of motions. -/
theorem uniform_pair (h : ¬HasInvariantProbability Γ X) :
    ∃ (T : Finset Γ) (n : ℕ), ∀ k : ℕ,
      ∃ (D : Net Γ X (Site Γ (Levels n)) (Fin (k+1))) (_ : Respects D),
        ∀ x l b c, (D.edge x ⟨1,l⟩ b c).pos ∈ Subgroup.closure (T : Set Γ) := by
  obtain ⟨n,_,fits⟩ := large h
  obtain ⟨d,hd,J,_,A,g,ha,hs,ht⟩ := fits n le_rfl (n+1)
  let T := Finset.univ.image g
  let H := Subgroup.closure (T : Set Γ)
  let _ : ContinuousConstSMul H X := ⟨fun s => continuous_const_smul s.val⟩
  let u (j : J) : H := ⟨g j, Subgroup.subset_closure
    (show g j ∈ T from Finset.mem_image_of_mem g (Finset.mem_univ j))⟩
  have pack : Fits H X (n+1) n := ⟨d,hd,J,inferInstance,A,u,ha,hs,ht⟩
  have grow (a : ℕ) : Fits H X a n :=
    (Fits.of_le H X (Nat.le_add_left a n)).trans (pack.grow a)
  refine ⟨T,n,fun k => ?_⟩
  obtain ⟨P⟩ := packing_of_fits (I := Fin n × Bool × Fin (k+1)) (grow _)
  obtain ⟨Q⟩ := packing_of_fits (I := Fin (n+1) × Bool × Fin (k+1))
    ((grow _).trans (Fits.of_le H X (Nat.le_succ n)))
  refine ⟨(join P Q).ambient.arrows,?_,?_⟩
  · rintro x ⟨v,i | i⟩ b c <;> rfl
  · intro x l b c
    exact H.mul_mem H.one_mem (H.inv_mem ((join P Q).step (l,b,c) ((1 : Γ)⁻¹ • x)).1.property)

end Paper5.Arrows
