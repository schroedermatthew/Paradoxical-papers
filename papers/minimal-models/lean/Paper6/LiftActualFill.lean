import Paper6.LiftActualBits

/-! # Adding end bits to the prescribed partial fields (§10.2)

Only fixed edges between active vertices can change. Arrows, including
formal loops, are pulled back from the base without alteration. -/

noncomputable section
namespace Paper6.Lift.Partial
open scoped Paper5.Grove
open Classical Finset Paper5 Paper5.Exterior Paper5.Reduction Paper6.Flow

variable {Γ X C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [Fintype C] {K : C → ℕ} [∀ c, NeZero (K c)]
  {m n ℓ h q : ℕ} {d : Basis Γ m} {A : Graph Γ X n ℓ}
  {S : Finset Γ} {D : Proper S} {hs : d.S ⊆ S} {ha : ∀ s ∈ A.T, s⁻¹ ∈ S}
  (u : Partial A d K q) (count : u.Counts D hs ha h) (size : q = 2*h+4)
  (room : q+2*h+4 ≤ m+3)

local notation "R" => u.residual count size room

def filledF (c : C) (i : Fin (K c)) (j : Index m) : C((R).Omega,ℤ) :=
  (u.f c i j).comp (R).proj + (R).correction c i j

def filledA (c : C) (i : Fin (K c)) (t : Fin n) : C((R).Omega,ℤ) :=
  (u.a c i t).comp (R).proj

theorem kept (c : C) (i : Fin (K c)) (j : Index m) (z : (R).Omega)
    (hit : (R).proj z ∈ u.P c ∨ (d.pos j)⁻¹ • (R).proj z ∈ u.P c) :
    u.filledF count size room c i j z = u.f c i j ((R).proj z) := by
  have zero : (R).correction c i j z = 0 := by
    by_contra hn
    obtain ⟨_,e,f⟩ := (R).correction_support c i j z hn
    exact hit.elim ((u.active _ _).mp e) ((u.active _ _).mp f)
  simp [filledF,zero]

theorem boundedF (c : C) (i : Fin (K c)) (j : Index m) (z : (R).Omega) :
    |u.filledF count size room c i j z| ≤ 1 := by
  by_cases he : (R).correction c i j z = 0
  · simpa [filledF,he] using u.boundF c i j ((R).proj z)
  obtain ⟨one,e,f⟩ := (R).correction_support c i j z he
  have eq := u.zeroF c i j ((R).proj z) ((u.active _ _).mp e) ((u.active _ _).mp f)
  simp [filledF,eq,one]

theorem boundedA (c : C) (i : Fin (K c)) (t : Fin n) (z : (R).Omega) :
    |u.filledA count size room c i t z| ≤ 1 := u.boundA _ _ _ _

theorem arrow_div (c : C) (i : Fin (K c)) (z : (R).Omega) :
    (A.pullback (R).proj (R).proj_smul).div (u.filledA count size room c i) z =
      A.div (u.a c i) ((R).proj z) := by
  have e : (A.pullback (R).proj (R).proj_smul).incoming z = A.incoming ((R).proj z) := by
    unfold Graph.incoming
    refine filter_congr fun t _ => ?_
    rfl
  rw [Graph.div,Graph.div,e]
  rfl

/-- All equations at every root hold after adding the correction. -/
theorem filled_div (c : C) (i : Fin (K c)) (z : (R).Omega) :
    layerDiv (A.pullback (R).proj (R).proj_smul) d.pos (u.filledF count size room c)
      (u.filledA count size room c) i z = u.p c := by
  rw [layerDiv,u.arrow_div count size room]
  have eq (j : Index m) :
      u.filledF count size room c i j z -
        u.filledF count size room c (prev (K c) i) j (d.pos j • z) =
      (u.f c i j ((R).proj z) - u.f c (prev (K c) i) j (d.pos j • (R).proj z)) +
        ((R).correction c i j z - (R).correction c (prev (K c) i) j (d.pos j • z)) := by
    simp only [filledF,add_apply,ContinuousMap.comp_apply,(R).proj_smul]
    abel
  simp_rw [eq]
  rw [sum_add_distrib,(R).correction_div]
  have e : (R).r ⟨c,ZMod.finEquiv _ i⟩ ((R).proj z) =
      u.p c - layerDiv A d.pos (u.f c) (u.a c) i ((R).proj z) :=
    u.missing_apply c i ((R).proj z)
  rw [e,layerDiv]
  abel

end Paper6.Lift.Partial
